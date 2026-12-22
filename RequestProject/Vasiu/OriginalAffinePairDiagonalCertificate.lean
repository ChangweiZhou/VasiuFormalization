import RequestProject.Vasiu.OriginalFiniteDiagonalsCommonStage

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
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {E : Subalgebra R0 R}
namespace FiniteAffineRestrictionMapData

/-- Every actual pair intersection appearing in the chosen finite family has
its literal stage diagonal ring map surjective. -/
def HasSurjectivePairDiagonals (F : A.FiniteAffineRestrictionMapData M E) : Prop :=
  ∀ (i j k : ι) (hk : (U k).1 = (U i).1 ⊓ (U j).1),
    Function.Surjective (F.stagePairDiagonal i j k
      (hk.le.trans inf_le_left) (hk.le.trans inf_le_right))

theorem exists_pairDiagonal_stage (F : A.FiniteAffineRestrictionMapData M E) (hE : E.FG) :
    ∃ (D : Subalgebra R0 R) (hED : E ≤ D), D.FG ∧
      (F.extend hED).HasSurjectivePairDiagonals := by
  classical
  let κ := {q : ι × ι × ι // (U q.2.2).1 = (U q.1).1 ⊓ (U q.2.1).1}
  obtain ⟨D,hED,hD,hs⟩ := A.finiteAffineDiagonals_common_stage M E hE F
    (fun q : κ => q.1.1) (fun q : κ => q.1.2.1) (fun q : κ => q.1.2.2)
    (fun q => q.2)
  refine ⟨D,hED,hD,?_⟩
  intro i j k hk
  exact hs ⟨(i,j,k),hk⟩

end FiniteAffineRestrictionMapData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData.exists_pairDiagonal_stage
