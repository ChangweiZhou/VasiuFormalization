import RequestProject.Vasiu.OriginalAffineStageRing
import RequestProject.Vasiu.CoherentSquareTensorMap

-- Mathlib v4.31: elaboration here is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search for these tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

/-! The SAME canonical triple tensor map of the actual descended restriction
functor. Its square is proved from F.composition. The four maps are the
literal stage restrictions; bijectivity is NOT assumed. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

def intersectionTensorMap (i j k l : ι)
    (hji : (U j).1 ≤ (U i).1) (hki : (U k).1 ≤ (U i).1)
    (hlj : (U l).1 ≤ (U j).1) (hlk : (U l).1 ≤ (U k).1) :
    let f := F.stageRestriction ⟨(i,j),hji⟩
    let g := F.stageRestriction ⟨(i,k),hki⟩
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI : Module (M.stageRing D i) (M.stageRing D j) :=
      f.toRingHom.toAlgebra.toModule
    letI : Module (M.stageRing D i) (M.stageRing D k) :=
      g.toRingHom.toAlgebra.toModule
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    ((M.stageRing D j) ⊗[M.stageRing D i] (M.stageRing D k)) →ₐ[D]
      M.stageRing D l :=
  coherentSquareTensorMap (F.stageRestriction ⟨(i,j),hji⟩) (F.stageRestriction ⟨(i,k),hki⟩)
    (F.stageRestriction ⟨(j,l),hlj⟩) (F.stageRestriction ⟨(k,l),hlk⟩) (F.stageRestriction_square i j k l hji hki hlj hlk)

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.intersectionTensorMap
