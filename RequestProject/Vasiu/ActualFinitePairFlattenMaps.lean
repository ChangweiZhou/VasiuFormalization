import RequestProject.Vasiu.ActualFiniteIncidenceCommonStage
import RequestProject.Vasiu.ActualLocalizedFinalStageFlatten

/-! Direct ring-map consumer of finitely many M1206 nested pair witnesses.
Every map is the actual flatten/transition map; its full map is unchanged. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
universe u v w
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
variable {P : Type u} {Q : Type v} {E : Type w}
  [Fintype P] [Fintype Q] [Fintype E]
variable (patch : P → Under i)
  (j : Q → Under i) (k : ∀ q, Under (j q).right) (l : ∀ q, Under (k q).right)
  (src : E → P) (dst : E → Q)
  (incidence : ∀ e, patch (src e) ⟶ actualLocalizedFinalIndex R i (j (dst e)) (k (dst e)) (l (dst e)))
  (s : Q → actualStageRing R i)

theorem exists_actualFinitePair_flatten_maps :
    ∃ C : ActualFiniteIncidenceCommonStage R i patch
        (fun q => actualLocalizedFinalIndex R i (j q) (k q) (l q)) src dst incidence,
      ∃ maps : ∀ q, actualLocalizedRefinedRing R i (s q) (j q) (k q) (l q) →+*
          actualLocalizedStageRing R i (s q) C.stage,
        (∀ q, maps q = actualLocalizedRefinedToOriginalStage R i (s q)
          (j q) (k q) (l q) (C.pairToCommon q)) ∧
        (∀ q, (actualLocalizedStageToFull R i (s q) C.stage).comp (maps q) =
          actualLocalizedRefinedToFull R i (s q) (j q) (k q) (l q)) := by
  obtain ⟨C⟩ := nonempty_actualFiniteIncidenceCommonStage R i patch
    (fun q => actualLocalizedFinalIndex R i (j q) (k q) (l q)) src dst incidence
  refine ⟨C, (fun q => actualLocalizedRefinedToOriginalStage R i (s q)
    (j q) (k q) (l q) (C.pairToCommon q)), (fun _ => rfl), ?_⟩
  intro q
  exact actualLocalizedRefinedToOriginalStage_full R i (s q)
    (j q) (k q) (l q) (C.pairToCommon q)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.exists_actualFinitePair_flatten_maps
