import RequestProject.Vasiu.AffineAutInvariantQuotientGeometry
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Exact scalar-preserving readback from smoothness of the actual invariant
ring to the same quotient structure. The ring-smoothness premise is explicit;
this receiver does not assert that smoothness descends. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open FiniteGroupQuotient
variable {O : Type} [CommRing O] {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) {G : Type} [Group G]
variable (ρ : G →* Aut (Over.mk p))

theorem affineAutInvariantQuotientStructure_smooth_of_invariantAlgebra
    (h : letI := p.sectionsAlgebra ⊤
      letI := affineAutSectionsAction p ρ
      letI := affineAutSectionsSMulCommClass p ρ
      Algebra.Smooth O (invariantSubalgebra O Γ(X,⊤) G)) :
    Smooth (affineAutInvariantQuotientStructure p ρ) := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  letI := h
  change Smooth (Spec.map (CommRingCat.ofHom
    (algebraMap O (invariantSubalgebra O Γ(X,⊤) G))))
  exact HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

end VasiuICM
#print axioms VasiuICM.affineAutInvariantQuotientStructure_smooth_of_invariantAlgebra
