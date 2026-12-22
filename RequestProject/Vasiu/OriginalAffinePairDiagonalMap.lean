import RequestProject.Vasiu.OriginalFinitePresentationAffineAtlas
import RequestProject.Vasiu.OriginalAffineStageScalarRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Separated

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The canonical diagonal-chart algebra map uses the literal structural
base and the SAME two actual restrictions, before and after descent. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

def affineAtlasPairDiagonalMap (U V W : A.carrier.Opens)
    (hWU : W ≤ U) (hWV : W ≤ V) :
    letI := A.hom.sectionsAlgebra U
    letI := A.hom.sectionsAlgebra V
    letI := A.hom.sectionsAlgebra W
    Γ(A.carrier,U) ⊗[R] Γ(A.carrier,V) →ₐ[R] Γ(A.carrier,W) := by
  letI := A.hom.sectionsAlgebra U
  letI := A.hom.sectionsAlgebra V
  letI := A.hom.sectionsAlgebra W
  exact Algebra.TensorProduct.lift (A.affineAtlasRestriction U W hWU)
    (A.affineAtlasRestriction V W hWV) (fun _ _ => Commute.all _ _)

 theorem affineAtlasPairDiagonalMap_tmul (U V W : A.carrier.Opens)
    (hWU : W ≤ U) (hWV : W ≤ V) (x : Γ(A.carrier,U)) (y : Γ(A.carrier,V)) :
    letI := A.hom.sectionsAlgebra U
    letI := A.hom.sectionsAlgebra V
    letI := A.hom.sectionsAlgebra W
    A.affineAtlasPairDiagonalMap U V W hWU hWV (x ⊗ₜ[R] y) =
      (A.carrier.presheaf.map (homOfLE hWU).op) x *
        (A.carrier.presheaf.map (homOfLE hWV).op) y := rfl

namespace FiniteAffineRestrictionMapData
variable {A} {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R}

def stagePairDiagonal (F : A.FiniteAffineRestrictionMapData M D)
    (i j k : ι) (hki : (U k).1 ≤ (U i).1) (hkj : (U k).1 ≤ (U j).1) :
    M.stageRing D i ⊗[D] M.stageRing D j →ₐ[D] M.stageRing D k :=
  Algebra.TensorProduct.lift (F.stageRestriction ⟨(i,k),hki⟩)
    (F.stageRestriction ⟨(j,k),hkj⟩) (fun _ _ => Commute.all _ _)

 theorem stagePairDiagonal_tmul (F : A.FiniteAffineRestrictionMapData M D)
    (i j k : ι) (hki : (U k).1 ≤ (U i).1) (hkj : (U k).1 ≤ (U j).1)
    (x : M.stageRing D i) (y : M.stageRing D j) :
    F.stagePairDiagonal i j k hki hkj (x ⊗ₜ[D] y) =
      F.stageRestriction ⟨(i,k),hki⟩ x * F.stageRestriction ⟨(j,k),hkj⟩ y := rfl

end FiniteAffineRestrictionMapData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasPairDiagonalMap_tmul
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData.stagePairDiagonal_tmul
