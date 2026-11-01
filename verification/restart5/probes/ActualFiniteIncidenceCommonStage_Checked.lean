import RequestProject.Vasiu.OriginalActualTailSpec
import Mathlib.CategoryTheory.Filtered.Basic

/-! A common ORIGINAL index for finitely many patch/pair stages and all chosen
incidence arrows. This records index triangles, not scheme-map coherence. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
universe u v w
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
variable {P : Type u} {Q : Type v} {E : Type w}
  [Fintype P] [Fintype Q] [Fintype E]
variable (patch : P → Under i) (pair : Q → Under i)
  (src : E → P) (dst : E → Q)
  (incidence : ∀ e, patch (src e) ⟶ pair (dst e))

structure ActualFiniteIncidenceCommonStage where
  stage : Under i
  patchToCommon : ∀ p, patch p ⟶ stage
  pairToCommon : ∀ q, pair q ⟶ stage
  triangle : ∀ e, incidence e ≫ pairToCommon (dst e) = patchToCommon (src e)

/-- Every finite actual incidence diagram has a common-stage certificate.
Parallel incidence arrows are retained separately in the finite arrow set. -/
theorem nonempty_actualFiniteIncidenceCommonStage :
    Nonempty (ActualFiniteIncidenceCommonStage R i patch pair src dst incidence) := by
  classical
  let O : Finset (Under i) := (Finset.univ.image patch) ∪ (Finset.univ.image pair)
  have hp (p : P) : patch p ∈ O := by simp [O]
  have hq (q : Q) : pair q ∈ O := by simp [O]
  let H : Finset (Σ' (X Y : Under i) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    Finset.univ.image (fun e : E =>
      ⟨patch (src e), pair (dst e), hp (src e), hq (dst e), incidence e⟩)
  obtain ⟨m,T,hT⟩ := IsFiltered.sup_exists O H
  refine ⟨⟨m, fun p => T (hp p), fun q => T (hq q), ?_⟩⟩
  intro e
  apply hT (hp (src e)) (hq (dst e))
  exact Finset.mem_image.mpr ⟨e,Finset.mem_univ e,rfl⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.nonempty_actualFiniteIncidenceCommonStage
