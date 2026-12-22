import RequestProject.Vasiu.OriginalStageIntersectionTensorMap
import RequestProject.Vasiu.OriginalStageIntersectionAmbientPushout
import RequestProject.Vasiu.CoherentTensorLeftCoefficientPushout

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

/-! The ambient extension of the SAME actual stage tensor map is bijective.
The original affine intersection supplies the pushout; no ambient isomorphism
or arbitrary tensor comparison is supplied as a hypothesis. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

theorem intersectionTensorMap_ambient_bijective (i j k l : ι)
    (hji : (U j).1 ≤ (U i).1) (hki : (U k).1 ≤ (U i).1)
    (hlj : (U l).1 ≤ (U j).1) (hlk : (U l).1 ≤ (U k).1)
    (hl : (U l).1 = (U j).1 ⊓ (U k).1) :
    let f := F.stageRestriction ⟨(i,j),hji⟩
    let g := F.stageRestriction ⟨(i,k),hki⟩
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI : Module (M.stageRing D i) (M.stageRing D j) := f.toRingHom.toAlgebra.toModule
    letI : Module (M.stageRing D i) (M.stageRing D k) := g.toRingHom.toAlgebra.toModule
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id R R)
      (F.intersectionTensorMap i j k l hji hki hlj hlk)) := by
  exact coherentSquareTensorMap_leftCoefficient_bijective_of_isPushout D R
    (F.stageRestriction ⟨(i,j),hji⟩) (F.stageRestriction ⟨(i,k),hki⟩)
    (F.stageRestriction ⟨(j,l),hlj⟩) (F.stageRestriction ⟨(k,l),hlk⟩)
    (F.stageRestriction_square i j k l hji hki hlj hlk)
    (F.intersection_ambient_isPushout i j k l hji hki hlj hlk hl)

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.intersectionTensorMap_ambient_bijective
