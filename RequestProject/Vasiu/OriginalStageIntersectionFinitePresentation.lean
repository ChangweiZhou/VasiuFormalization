import RequestProject.Vasiu.OriginalAffineStageRing
import RequestProject.Vasiu.CoherentSquareTensorMap

-- Mathlib v4.31: elaboration here is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search for these tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

/-! Finite presentation of the actual relative tensor domain, using named
stage rings to keep polynomial presentations opaque to instance synthesis. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

theorem intersectionTensorDomain_finitePresentation (i j k : ι)
    (hji : (U j).1 ≤ (U i).1) (hki : (U k).1 ≤ (U i).1) :
    let f := F.stageRestriction ⟨(i,j),hji⟩
    let g := F.stageRestriction ⟨(i,k),hki⟩
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI : Module (M.stageRing D i) (M.stageRing D j) := f.toRingHom.toAlgebra.toModule
    letI : Module (M.stageRing D i) (M.stageRing D k) := g.toRingHom.toAlgebra.toModule
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    Algebra.FinitePresentation D
      ((M.stageRing D j) ⊗[M.stageRing D i] (M.stageRing D k)) :=
  coherentSquareTensorDomain_finitePresentation
    (F.stageRestriction ⟨(i,j),hji⟩) (F.stageRestriction ⟨(i,k),hki⟩)

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.intersectionTensorDomain_finitePresentation
