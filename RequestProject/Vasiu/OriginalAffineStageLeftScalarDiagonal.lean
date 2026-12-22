import RequestProject.Vasiu.OriginalAffinePairDiagonalMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}
namespace FiniteAffineFamilyPolynomialModelData

def leftScalarStageRing (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (T : Type u) [CommRing T] [Algebra E T] (i : ι) : Type u :=
  T ⊗[E] M.stageRing E i

instance leftScalarStageRing_commRing (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (T : Type u) [CommRing T] [Algebra E T] (i : ι) :
    CommRing (M.leftScalarStageRing E T i) :=
  inferInstanceAs (CommRing (T ⊗[E] M.stageRing E i))

instance leftScalarStageRing_algebra (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (T : Type u) [CommRing T] [Algebra E T] (i : ι) :
    Algebra T (M.leftScalarStageRing E T i) :=
  inferInstanceAs (Algebra T (T ⊗[E] M.stageRing E i))

end FiniteAffineFamilyPolynomialModelData
namespace FiniteAffineRestrictionMapData
variable {M : A.FiniteAffineFamilyPolynomialModelData U R0} {E : Subalgebra R0 R}

def stageLeftScalarRestriction (F : A.FiniteAffineRestrictionMapData M E)
    (T : Type u) [CommRing T] [Algebra E T] (a : A.AffineFamilyRestrictionIndex U) :
    M.leftScalarStageRing E T a.1.1 →ₐ[T] M.leftScalarStageRing E T a.1.2 :=
  Algebra.TensorProduct.map (AlgHom.id T T) (F.stageRestriction a)

def stageLeftScalarPairDiagonal (F : A.FiniteAffineRestrictionMapData M E)
    (T : Type u) [CommRing T] [Algebra E T]
    (i j k : ι) (hki : (U k).1 ≤ (U i).1) (hkj : (U k).1 ≤ (U j).1) :
    (M.leftScalarStageRing E T i) ⊗[T] (M.leftScalarStageRing E T j) →ₐ[T]
      M.leftScalarStageRing E T k :=
  Algebra.TensorProduct.lift (F.stageLeftScalarRestriction T ⟨(i,k),hki⟩)
    (F.stageLeftScalarRestriction T ⟨(j,k),hkj⟩) (fun _ _ => Commute.all _ _)

end FiniteAffineRestrictionMapData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData.stageLeftScalarPairDiagonal
