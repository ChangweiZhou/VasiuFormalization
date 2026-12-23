import RequestProject.Vasiu.ProjectiveOverlapLaurentAlgebra
import RequestProject.Vasiu.ProjectiveAffineGenericDifferentialInjection
import RequestProject.Vasiu.ProjectiveChartOverlapAffine
import RequestProject.Vasiu.EtalePolynomialDifferentialCoefficient
import Mathlib.LinearAlgebra.Finsupp.Defs

/-! A numerical residue on the ORIGINAL target overlap differential sections.
The dx coefficient is constructed via the actual affine Kaehler equivalence
and the produced etale-polynomial frame, then the actual Laurent chart map.
No differential-frame or sheaf/model comparison is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

abbrev targetOverlap (K : Type u) [Field K] : (P1Proj K).Opens := U₀ K ⊓ U₁ K

def targetOverlapCoefficientInSectionRing (K : Type u) [Field K] :
    Γ((p1Struct K).kaehler,targetOverlap K) ≃ₗ[Γ(P1Proj K,targetOverlap K)]
      Γ(P1Proj K,targetOverlap K) := by
  let O := targetOverlap K
  let hO : IsAffineOpen O := chart_overlap_isAffineOpen K 0 1 zero_ne_one_fin2
  letI := (p1Struct K).sectionsAlgebra O
  letI := (chartSubopenPolynomialMap K 0 1 zero_ne_one_fin2 O inf_le_left).toAlgebra
  letI := chartSubopenPolynomial_scalarTower K 0 1 zero_ne_one_fin2 O inf_le_left
  letI : Algebra.Etale (Polynomial K) Γ(P1Proj K,O) :=
    (chartSubopenPolynomialMap_etale K 0 1 zero_ne_one_fin2 O inf_le_left hO).toAlgebra
  exact (affineKaehlerSectionsEquiv (p1Struct K) O hO).symm.trans
    (etalePolynomialDifferentialEquiv K Γ(P1Proj K,O))

def targetOverlapDifferentialCoefficient (K : Type u) [Field K] :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    Γ((p1Struct K).kaehler,targetOverlap K) →ₗ[K] LaurentPolynomial K := by
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
    Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
  letI : IsScalarTower K Γ(P1Proj K,targetOverlap K)
      Γ((p1Struct K).kaehler,targetOverlap K) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (overlapLaurentAlgEquiv K).toLinearMap.comp
    ((targetOverlapCoefficientInSectionRing K).toLinearMap.restrictScalars K)

def targetOverlapResidue (K : Type u) [Field K] :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    Γ((p1Struct K).kaehler,targetOverlap K) →ₗ[K] K := by
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
    Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
  exact (Finsupp.lapply (-1 : ℤ)).comp
    ((AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap.comp (targetOverlapDifferentialCoefficient K))

theorem targetOverlapResidue_apply (K : Type u) [Field K]
    (s : Γ((p1Struct K).kaehler,targetOverlap K)) :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    targetOverlapResidue K s = (targetOverlapDifferentialCoefficient K s).coeff (-1) := rfl

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.targetOverlapCoefficientInSectionRing
#print axioms VasiuICM.ProjectiveLine.targetOverlapResidue
