import Mathlib.RingTheory.FiniteStability
import RequestProject.Vasiu.OriginalAffineRestrictionFunctorData
import RequestProject.Vasiu.OriginalAffineStageModelInstances

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A named actual stage ring, hiding only its presentation from repeated
instance synthesis. The carrier and all restriction maps remain literal. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}
namespace FiniteAffineFamilyPolynomialModelData

def stageRing (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (i : ι) : Type u := D ⊗[R0] M.model i

instance stageRing_commRing (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (i : ι) : CommRing (M.stageRing D i) :=
  M.stageModel_commRing D i

instance stageRing_algebra (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (i : ι) : Algebra D (M.stageRing D i) :=
  M.stageModel_algebra D i

instance stageRing_finitePresentation (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (i : ι) : Algebra.FinitePresentation D (M.stageRing D i) := by
  change Algebra.FinitePresentation D (D ⊗[R0] M.model i)
  infer_instance

end FiniteAffineFamilyPolynomialModelData
namespace FiniteAffineRestrictionFunctorData
variable {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

def stageRestriction (a : A.AffineFamilyRestrictionIndex U) :
    M.stageRing D a.1.1 →ₐ[D] M.stageRing D a.1.2 := F.map a

theorem stageRestriction_square (i j k l : ι)
    (hji : (U j).1 ≤ (U i).1) (hki : (U k).1 ≤ (U i).1)
    (hlj : (U l).1 ≤ (U j).1) (hlk : (U l).1 ≤ (U k).1) :
    (F.stageRestriction ⟨(j,l),hlj⟩).comp (F.stageRestriction ⟨(i,j),hji⟩) =
      (F.stageRestriction ⟨(k,l),hlk⟩).comp (F.stageRestriction ⟨(i,k),hki⟩) := by
  change (F.map ⟨(j,l),hlj⟩).comp (F.map ⟨(i,j),hji⟩) =
    (F.map ⟨(k,l),hlk⟩).comp (F.map ⟨(i,k),hki⟩)
  rw [F.composition,F.composition]

end FiniteAffineRestrictionFunctorData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageRestriction_square
