import RequestProject.Vasiu.OriginalOverlapTraceResidue
import RequestProject.Vasiu.OverlapTraceFunctionCoefficient
import RequestProject.Vasiu.LaurentVectorResidue

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The literal coefficient(-1) of the actual overlap trace equals the
checked Laurent-vector residue pairing. No numerical pairing is supplied. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped BigOperators Matrix
namespace VasiuICM.ProjectiveLine
open LaurentDuality

theorem residuePair_eq_dot_coefficient {K : Type u} [Field K]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (r v : ι → LaurentPolynomial K) :
    residuePair r v = (dotProduct r v).coeff (-1) := by
  change (∑ i, (r i*v i).coeff (-1)) = (∑ i, r i*v i).coeff (-1)
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]

theorem originalTraceResidue_eq_residuePair_of_coefficient
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) (hg : g ≫ p1Struct K = sX)
    (T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler)
    (f c : Γ(X,g ⁻¹ᵁ targetOverlap K)) (w : Γ(sX.kaehler,g ⁻¹ᵁ targetOverlap K))
    {ι : Type v} [Fintype ι] [DecidableEq ι] (r v : ι → LaurentPolynomial K)
    (h : overlapTraceFunctionCoefficient K sX g T f w c = dotProduct r v) :
    originalPreimageOverlapTraceResidue K sX g hg T ((f*c) • w) = residuePair r v := by
  rw [originalPreimageOverlapTraceResidue_apply,targetOverlapResidue_apply,
    ← overlapTraceFunctionCoefficient_apply,h,residuePair_eq_dot_coefficient]

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.originalTraceResidue_eq_residuePair_of_coefficient

