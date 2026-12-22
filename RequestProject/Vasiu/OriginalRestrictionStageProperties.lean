import RequestProject.Vasiu.OriginalIntersectionTensorFamily

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Names for the two exact finite-stage properties needed by native gluing.
Neither property includes or assumes a glued scheme. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

def HasOpenRestrictions : Prop := ∀ a : A.AffineFamilyRestrictionIndex U,
  IsOpenImmersion (Spec.map (CommRingCat.ofHom (F.map a).toRingHom))

def HasIntersectionPushouts : Prop := ∀ a : A.AffineFamilyIntersectionIndex U,
  IsPushout
    (CommRingCat.ofHom (F.stageRestriction ⟨(a.1.1,a.1.2.1),a.2.1⟩).toRingHom)
    (CommRingCat.ofHom (F.stageRestriction ⟨(a.1.1,a.1.2.2.1),a.2.2.1⟩).toRingHom)
    (CommRingCat.ofHom (F.stageRestriction ⟨(a.1.2.1,a.1.2.2.2),a.2.2.2.1⟩).toRingHom)
    (CommRingCat.ofHom (F.stageRestriction ⟨(a.1.2.2.1,a.1.2.2.2),a.2.2.2.2.1⟩).toRingHom)

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.HasOpenRestrictions
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.HasIntersectionPushouts
