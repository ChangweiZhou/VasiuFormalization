import RequestProject.Vasiu.OriginalAffineStageDiagonalAmbientSurjective
import RequestProject.Vasiu.OriginalAffineStageLeftScalarDiagonal
import RequestProject.Vasiu.FiniteFamilyMapEventuallySurjective
import RequestProject.Vasiu.TensorLiftOfCoefficientSurjective

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

/-- A single actual coefficient enlargement handles a finite list of original
pair intersections, retaining both chosen restriction legs for every pair. -/
theorem finiteAffineDiagonals_eventually_surjective
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (F : A.FiniteAffineRestrictionMapData M E)
    {κ : Type w} [Fintype κ] (i j k : κ → ι)
    (hk : ∀ p, (U (k p)).1 = (U (i p)).1 ⊓ (U (j p)).1)
    (T0 : Subalgebra E R) (hT0 : T0.FG) :
    ∃ T : Subalgebra E R, T0 ≤ T ∧ T.FG ∧ ∀ p,
      Function.Surjective (F.stageLeftScalarPairDiagonal T (i p) (j p) (k p)
        ((hk p).le.trans inf_le_left) ((hk p).le.trans inf_le_right)) := by
  let B (p : κ) := M.stageRing E (i p) ⊗[E] M.stageRing E (j p)
  let C (p : κ) := M.stageRing E (k p)
  let f (p : κ) : B p →ₐ[E] C p :=
    F.stagePairDiagonal (i p) (j p) (k p)
      ((hk p).le.trans inf_le_left) ((hk p).le.trans inf_le_right)
  obtain ⟨T,hT0T,hT,hs⟩ := finite_family_maps_eventually_surjective B C f T0 hT0
    (fun p => A.finiteAffineStageDiagonal_ambient_surjective M E F (i p) (j p) (k p) (hk p))
  refine ⟨T,hT0T,hT,?_⟩
  intro p
  exact tensorLift_of_leftCoefficient_surjective _ _ (hs p)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineDiagonals_eventually_surjective
