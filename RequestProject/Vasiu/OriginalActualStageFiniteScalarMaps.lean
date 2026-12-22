import RequestProject.Vasiu.OriginalActualStageScalarMap
import RequestProject.Vasiu.OriginalActualStageScalarMapTransport

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Finitely many varying-source and varying-target maps
at one common literal original stage, retaining each full comparison square. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
local instance finiteScalarMapsFullAlgebra : Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) :=
  actualStageFullAlgebra R i
local instance finiteScalarMapsTailAlgebra (j : Under i) : Algebra (actualStageRing R i) (actualStageRing R j.right) :=
  actualStageTailAlgebra R i j

/-- A finite family descends simultaneously, without requiring common source or target algebras. -/
theorem originalActualStage_finite_scalarMaps_descend
    (n : ℕ) (A B : Fin n → Type)
    [∀ z, CommRing (A z)] [∀ z, CommRing (B z)]
    [∀ z, Algebra (actualStageRing R i) (A z)]
    [∀ z, Algebra (actualStageRing R i) (B z)]
    [∀ z, Algebra.FinitePresentation (actualStageRing R i) (A z)]
    (f : ∀ z, originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] A z →ₐ[
      originalPrescribedDrinfeldLimitRing R]
      originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B z) :
    ∃ j : Under i, ∃ f0 : ∀ z,
      actualStageRing R j.right ⊗[actualStageRing R i] A z →ₐ[actualStageRing R j.right]
        actualStageRing R j.right ⊗[actualStageRing R i] B z,
      ∀ z, (actualStageTensorToFull R i (B z) j).comp
          ((f0 z).restrictScalars (actualStageRing R i)) =
        ((f z).restrictScalars (actualStageRing R i)).comp
          (actualStageTensorToFull R i (A z) j) := by
  classical
  choose j f0 hf using fun z => originalActualStage_scalarMap_descends R i (A z) (B z) (f z)
  obtain ⟨k,hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  let h (z : Fin n) : j z ⟶ k :=
    Classical.choice (hk (Finset.mem_image.mpr ⟨z,Finset.mem_univ z,rfl⟩))
  refine ⟨k,fun z => actualStageScalarMapTransport R i (B z) (A z) (h z) (f0 z),?_⟩
  intro z
  exact actualStageScalarMapTransport_full R i (B z) (A z) (h z) (f0 z) (f z) (hf z)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalActualStage_finite_scalarMaps_descend
