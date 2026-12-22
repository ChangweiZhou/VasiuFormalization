import RequestProject.Vasiu.OriginalModelIntersectionPushout
import RequestProject.Vasiu.CoherentSquareTensorMapBijective

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

/-! Actual ambient bijectivity of the SAME canonical tensor map formed from
chosen original-model restrictions. No tensor map or coherence premise is supplied. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} (M : A.FiniteAffineFamilyPolynomialModelData U R0)

theorem finiteAffineModel_square_comm (i j k l : ι)
    (hji : (U j).1 ≤ (U i).1) (hki : (U k).1 ≤ (U i).1)
    (hlj : (U l).1 ≤ (U j).1) (hlk : (U l).1 ≤ (U k).1) :
    (A.finiteAffineModelRestriction M ⟨(j,l),hlj⟩).comp
        (A.finiteAffineModelRestriction M ⟨(i,j),hji⟩) =
      (A.finiteAffineModelRestriction M ⟨(k,l),hlk⟩).comp
        (A.finiteAffineModelRestriction M ⟨(i,k),hki⟩) := by
  rw [A.finiteAffineModelRestriction_comp,A.finiteAffineModelRestriction_comp]

/-- Bijectivity applies to this exact canonical map; not merely existence of
an isomorphism between the source and target rings. -/
theorem finiteAffineModel_intersectionTensorMap_bijective (i j k l : ι)
    (hji : (U j).1 ≤ (U i).1) (hki : (U k).1 ≤ (U i).1)
    (hlj : (U l).1 ≤ (U j).1) (hlk : (U l).1 ≤ (U k).1)
    (hl : (U l).1 = (U j).1 ⊓ (U k).1) :
    let f := A.finiteAffineModelRestriction M ⟨(i,j),hji⟩
    let g := A.finiteAffineModelRestriction M ⟨(i,k),hki⟩
    let left := A.finiteAffineModelRestriction M ⟨(j,l),hlj⟩
    let right := A.finiteAffineModelRestriction M ⟨(k,l),hlk⟩
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    Function.Bijective (coherentSquareTensorMap f g left right
      (A.finiteAffineModel_square_comm M i j k l hji hki hlj hlk)) :=
  coherentSquareTensorMap_bijective_of_isPushout _ _ _ _ _
    (A.finiteAffineModel_intersection_isPushout M i j k l hji hki hlj hlk hl)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineModel_intersectionTensorMap_bijective
