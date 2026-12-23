import RequestProject.Vasiu.OriginalStageIntersectionTensorMap
import RequestProject.Vasiu.CoefficientStageSquareFlattenPushout
import RequestProject.Vasiu.CoherentTensorCoefficientPushoutOfBijective

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

/-! The actual SAME restriction functor has a pushout intersection square
at the flattened eventual stage. The hypothesis concerns scalar extension
of its literal canonical intersection map, not an independently chosen map. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

-- Mathlib v4.34: this declaration takes longer to elaborate.
set_option maxHeartbeats 4000000 in
theorem intersection_flattened_isPushout (E : Subalgebra D R) (i j k l : ι)
    (hji : (U j).1 ≤ (U i).1) (hki : (U k).1 ≤ (U i).1)
    (hlj : (U l).1 ≤ (U j).1) (hlk : (U l).1 ≤ (U k).1) :
    let f := F.stageRestriction ⟨(i,j),hji⟩
    let g := F.stageRestriction ⟨(i,k),hki⟩
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI : Module (M.stageRing D i) (M.stageRing D j) := f.toRingHom.toAlgebra.toModule
    letI : Module (M.stageRing D i) (M.stageRing D k) := g.toRingHom.toAlgebra.toModule
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id E E)
      (F.intersectionTensorMap i j k l hji hki hlj hlk)) →
    IsPushout
      (CommRingCat.ofHom ((F.extend (le_flattenCoefficientStage D E)).stageRestriction ⟨(i,j),hji⟩).toRingHom)
      (CommRingCat.ofHom ((F.extend (le_flattenCoefficientStage D E)).stageRestriction ⟨(i,k),hki⟩).toRingHom)
      (CommRingCat.ofHom ((F.extend (le_flattenCoefficientStage D E)).stageRestriction ⟨(j,l),hlj⟩).toRingHom)
      (CommRingCat.ofHom ((F.extend (le_flattenCoefficientStage D E)).stageRestriction ⟨(k,l),hlk⟩).toRingHom) := by
  dsimp only
  intro hb
  have hp := coherentSquareTensorMap_coefficient_isPushout_of_left_bijective D E
    (F.stageRestriction ⟨(i,j),hji⟩) (F.stageRestriction ⟨(i,k),hki⟩)
    (F.stageRestriction ⟨(j,l),hlj⟩) (F.stageRestriction ⟨(k,l),hlk⟩)
    (F.stageRestriction_square i j k l hji hki hlj hlk) hb
  exact coefficientStage_square_flatten_isPushout D E
    (F.map ⟨(i,j),hji⟩) (F.map ⟨(i,k),hki⟩)
    (F.map ⟨(j,l),hlj⟩) (F.map ⟨(k,l),hlk⟩) hp

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.intersection_flattened_isPushout
