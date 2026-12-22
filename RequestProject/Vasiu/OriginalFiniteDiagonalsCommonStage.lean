import RequestProject.Vasiu.OriginalFiniteDiagonalCoefficientsEventuallySurjective
import RequestProject.Vasiu.OriginalAffineDiagonalCoefficientFlatten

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

/-- All canonical pair diagonals are surjective at ONE flattened actual stage. -/
theorem finiteAffineDiagonals_common_stage
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (hE : E.FG) (F : A.FiniteAffineRestrictionMapData M E)
    {κ : Type w} [Fintype κ] (i j k : κ → ι)
    (hk : ∀ p, (U (k p)).1 = (U (i p)).1 ⊓ (U (j p)).1) :
    ∃ (D : Subalgebra R0 R) (hED : E ≤ D), D.FG ∧ ∀ p,
      (F.extend hED).PairDiagonalSurjective (i p) (j p) (k p) (hk p) := by
  obtain ⟨T,_,hT,hs⟩ := A.finiteAffineDiagonals_coefficient_eventually_surjective M E F i j k hk
    ⊥ (Subalgebra.fg_bot)
  refine ⟨flattenCoefficientStage E T,le_flattenCoefficientStage E T,
    flattenCoefficientStage_fg E hE T hT,?_⟩
  intro p
  exact F.pairDiagonalCoefficientSurjective_flatten T (i p) (j p) (k p) (hk p) (hs p)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineDiagonals_common_stage
