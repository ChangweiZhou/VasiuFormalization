import RequestProject.Vasiu.NoetherianAffineAutInvariantQuotientFiniteType

/-! Actual finite presentation of the invariant section algebra over the
Noetherian ground. This is not a formal-smoothness or smoothness assertion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open FiniteGroupQuotient
variable {O : Type} [CommRing O] [IsNoetherianRing O]
  {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) [LocallyOfFinitePresentation p]
variable {G : Type} [Group G] [Finite G] (ρ : G →* Aut (Over.mk p))

theorem affineAutSections_invariants_finitePresentation_noetherian :
    letI := p.sectionsAlgebra ⊤
    letI := affineAutSectionsAction p ρ
    letI := affineAutSectionsSMulCommClass p ρ
    Algebra.FinitePresentation O (invariantSubalgebra O Γ(X,⊤) G) := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  letI := structural_affine_globalSections_finitePresentation p
  exact Algebra.FinitePresentation.of_finiteType.mp
    (finiteType_invariants_of_noetherian O Γ(X,⊤) G)

theorem affineAutInvariantQuotientStructure_locallyOfFinitePresentation_noetherian :
    LocallyOfFinitePresentation (affineAutInvariantQuotientStructure p ρ) := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  letI := affineAutSections_invariants_finitePresentation_noetherian p ρ
  change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
    (algebraMap O (invariantSubalgebra O Γ(X,⊤) G))))
  exact HasRingHomProperty.Spec_iff.mpr
    (RingHom.finitePresentation_algebraMap.mpr inferInstance)

end VasiuICM
#print axioms VasiuICM.affineAutSections_invariants_finitePresentation_noetherian
#print axioms VasiuICM.affineAutInvariantQuotientStructure_locallyOfFinitePresentation_noetherian
