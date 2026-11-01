import RequestProject.Vasiu.ActualLocalizedAtlasAssembly
import RequestProject.Vasiu.OriginalActualAtlasFiniteLabels

/-! The finite list is the EXISTING single enumeration of a genuine
cover together with all its pair/triple intersections. No new atlas indexing
infrastructure is introduced. The original cover, exact open readbacks, and
sections algebras are retained alongside one produced refined ring diagram. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve AbelianSchemeCore

structure ProducedLocalizedFiniteAtlas (R : Type) [CommRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s)))) where
  labels : OriginalActualAtlasFiniteLabels A
  model : ProducedRebasedLocalizedRingDiagram R i s A labels.W

/-- The source atlas theorem supplies the actual cover and its finite-index
sum enumeration using Fintype.equivFin. The localized diagram theorem models
that SAME chart/pair/triple family at one refined original stage. -/
theorem nonempty_producedLocalizedFiniteAtlas
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s)))) :
    Nonempty (ProducedLocalizedFiniteAtlas R i s A) := by
  obtain ⟨L⟩ := nonempty_originalActualAtlasFiniteLabels A
  obtain ⟨D⟩ := finite_actualLocalizedAtlas_ringDiagram R i s A L.size L.W
  exact ⟨⟨L,D⟩⟩

/-- Explicit cover-bearing endpoint. The witness type also retains chart,
pair, triple and gluing-triple readbacks and finite presentation of every
original section algebra. -/
theorem exists_actualLocalized_finiteCover_ringDiagram
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s)))) :
    ∃ L : OriginalActualAtlasFiniteLabels A,
      (⨆ n, (L.W n).1) = ⊤ ∧
      Nonempty (ProducedRebasedLocalizedRingDiagram R i s A L.W) := by
  obtain ⟨D⟩ := nonempty_producedLocalizedFiniteAtlas R i s A
  exact ⟨D.labels,D.labels.W_iSup,⟨D.model⟩⟩

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.nonempty_producedLocalizedFiniteAtlas
#print axioms VasiuICM.ActualStageAtlas.exists_actualLocalized_finiteCover_ringDiagram
