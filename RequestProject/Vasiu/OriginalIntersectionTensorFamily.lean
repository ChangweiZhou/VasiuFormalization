import RequestProject.Vasiu.OriginalStageIntersectionTensorMap
import RequestProject.Vasiu.OriginalStageIntersectionFinitePresentation

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

/-! The finite family of genuine intersection squares in ONE original
restriction model. The domain name hides presentation unfolding only. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] (U : ι → A.carrier.affineOpens)

def AffineFamilyIntersectionIndex :=
  {q : ι × ι × ι × ι //
    (U q.2.1).1 ≤ (U q.1).1 ∧
    (U q.2.2.1).1 ≤ (U q.1).1 ∧
    (U q.2.2.2).1 ≤ (U q.2.1).1 ∧
    (U q.2.2.2).1 ≤ (U q.2.2.1).1 ∧
    (U q.2.2.2).1 = (U q.2.1).1 ⊓ (U q.2.2.1).1}

instance : Fintype (A.AffineFamilyIntersectionIndex U) := by
  classical
  unfold AffineFamilyIntersectionIndex
  infer_instance

namespace FiniteAffineRestrictionFunctorData
variable {U} {R0 : Subalgebra ℤ R}
  {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

def intersectionDomain (a : A.AffineFamilyIntersectionIndex U) : Type u :=
  let f := F.stageRestriction ⟨(a.1.1,a.1.2.1),a.2.1⟩
  let g := F.stageRestriction ⟨(a.1.1,a.1.2.2.1),a.2.2.1⟩
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI : Module (M.stageRing D a.1.1) (M.stageRing D a.1.2.1) := f.toRingHom.toAlgebra.toModule
  letI : Module (M.stageRing D a.1.1) (M.stageRing D a.1.2.2.1) := g.toRingHom.toAlgebra.toModule
  (M.stageRing D a.1.2.1) ⊗[M.stageRing D a.1.1] (M.stageRing D a.1.2.2.1)

instance intersectionDomain_commRing (a : A.AffineFamilyIntersectionIndex U) :
    CommRing (F.intersectionDomain a) := by
  let f := F.stageRestriction ⟨(a.1.1,a.1.2.1),a.2.1⟩
  let g := F.stageRestriction ⟨(a.1.1,a.1.2.2.1),a.2.2.1⟩
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI : Module (M.stageRing D a.1.1) (M.stageRing D a.1.2.1) := f.toRingHom.toAlgebra.toModule
  letI : Module (M.stageRing D a.1.1) (M.stageRing D a.1.2.2.1) := g.toRingHom.toAlgebra.toModule
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  unfold intersectionDomain
  infer_instance

instance intersectionDomain_algebra (a : A.AffineFamilyIntersectionIndex U) :
    Algebra D (F.intersectionDomain a) := by
  let f := F.stageRestriction ⟨(a.1.1,a.1.2.1),a.2.1⟩
  let g := F.stageRestriction ⟨(a.1.1,a.1.2.2.1),a.2.2.1⟩
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI : Module (M.stageRing D a.1.1) (M.stageRing D a.1.2.1) := f.toRingHom.toAlgebra.toModule
  letI : Module (M.stageRing D a.1.1) (M.stageRing D a.1.2.2.1) := g.toRingHom.toAlgebra.toModule
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  unfold intersectionDomain
  infer_instance

instance intersectionDomain_finitePresentation (a : A.AffineFamilyIntersectionIndex U) :
    Algebra.FinitePresentation D (F.intersectionDomain a) := by
  let f := F.stageRestriction ⟨(a.1.1,a.1.2.1),a.2.1⟩
  let g := F.stageRestriction ⟨(a.1.1,a.1.2.2.1),a.2.2.1⟩
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI : Module (M.stageRing D a.1.1) (M.stageRing D a.1.2.1) := f.toRingHom.toAlgebra.toModule
  letI : Module (M.stageRing D a.1.1) (M.stageRing D a.1.2.2.1) := g.toRingHom.toAlgebra.toModule
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  exact F.intersectionTensorDomain_finitePresentation
    a.1.1 a.1.2.1 a.1.2.2.1 a.2.1 a.2.2.1

def intersectionMap (a : A.AffineFamilyIntersectionIndex U) :
    F.intersectionDomain a →ₐ[D] M.stageRing D a.1.2.2.2 :=
  F.intersectionTensorMap a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2
    a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1

end FiniteAffineRestrictionFunctorData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.intersectionDomain_finitePresentation
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.intersectionMap
