import RequestProject.Vasiu.NoetherianFiniteTypeInvariants
import RequestProject.Vasiu.AffineAutInvariantQuotientGeometry

/-! Finite type of the actual local invariant quotient over a Noetherian ground.
No freeness, graph condition, or finite-coefficient witness is assumed here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open FiniteGroupQuotient
variable {O : Type} [CommRing O] [IsNoetherianRing O]
  {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) [LocallyOfFinitePresentation p]
variable {G : Type} [Group G] [Finite G] (ρ : G →* Aut (Over.mk p))

theorem affineAutInvariantQuotientStructure_locallyOfFiniteType_noetherian :
    LocallyOfFiniteType (affineAutInvariantQuotientStructure p ρ) := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  letI := structural_affine_globalSections_finitePresentation p
  letI := finiteType_invariants_of_noetherian O Γ(X,⊤) G
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
    (algebraMap O (invariantSubalgebra O Γ(X,⊤) G))))
  exact HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

end VasiuICM
#print axioms VasiuICM.affineAutInvariantQuotientStructure_locallyOfFiniteType_noetherian
