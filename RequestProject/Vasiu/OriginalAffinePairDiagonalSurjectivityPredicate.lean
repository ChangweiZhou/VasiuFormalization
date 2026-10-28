import RequestProject.Vasiu.OriginalAffinePairDiagonalMap

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {E : Subalgebra R0 R}

/-- A named certificate for the literal canonical pair diagonal. -/
def PairDiagonalSurjective (F : A.FiniteAffineRestrictionMapData M E)
    (i j k : ι) (hk : (U k).1 = (U i).1 ⊓ (U j).1) : Prop :=
  Function.Surjective (F.stagePairDiagonal i j k
    (hk.le.trans inf_le_left) (hk.le.trans inf_le_right))

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData.PairDiagonalSurjective
