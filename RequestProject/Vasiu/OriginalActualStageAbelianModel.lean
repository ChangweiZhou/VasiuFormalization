import RequestProject.Vasiu.OriginalActualStageCompatibleCommGroup
import RequestProject.Vasiu.GeometricallyConnectedSurjectiveDescent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Genuine abelian model at the SAME original stage. Geometric connectedness
is the original algebraically-closed-field fibre predicate, not connectedness
of the total space. All original operation readbacks are retained. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R)))}

theorem OriginalActualStageCompatibleCommGroup.connected_fibres
    (M : OriginalActualStageCompatibleCommGroup R i A) :
    HasGeometricallyConnectedFibres M.group.hom := by
  let g := Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R M.stage))
  letI : Surjective g := (originalPrescribedLimitProjection_fpqc R M.stage).2.1
  exact HasGeometricallyConnectedFibres.of_surjective_baseChange M.group.hom g
    (A.connected_fibres.of_carrier_iso M.fullIso M.fullIso_over)

/-- Strengthens, rather than replaces, the compatible original-stage witness. -/
structure OriginalActualStageAbelianModel
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R))))
    extends OriginalActualStageCompatibleCommGroup R i A where
  connected_fibres : HasGeometricallyConnectedFibres group.hom

def OriginalActualStageAbelianModel.abelianScheme
    (M : OriginalActualStageAbelianModel R i A) :
    AbelianSchemeCore (Spec (.of (actualStageRing R M.stage))) where
  toCommGroupSchemeOver := M.group
  smooth_hom := M.smooth
  isProper_hom := M.proper
  connected_fibres := M.connected_fibres

@[simp] theorem OriginalActualStageAbelianModel.abelianScheme_group
    (M : OriginalActualStageAbelianModel R i A) :
    M.abelianScheme.toCommGroupSchemeOver = M.group := rfl

/-- The same stage, carrier, operations, full pullback and original-map
compatibilities are preserved; the missing geometric fibre field is proved. -/
theorem nonempty_originalActualStageAbelianModel
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R)))) :
    Nonempty (OriginalActualStageAbelianModel R i A) := by
  obtain ⟨M⟩ := nonempty_originalActualStageCompatibleCommGroup R i A
  exact ⟨{ toOriginalActualStageCompatibleCommGroup := M
           connected_fibres := M.connected_fibres }⟩
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.OriginalActualStageCompatibleCommGroup.connected_fibres
#print axioms VasiuICM.ActualStageAtlas.nonempty_originalActualStageAbelianModel
