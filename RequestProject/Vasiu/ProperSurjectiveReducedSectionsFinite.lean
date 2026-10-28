import RequestProject.Vasiu.AffineStructuralSectionMap
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.RingTheory.Noetherian.Basic

/-! A supplied finite global-section module descends along an actual proper
surjection onto a reduced scheme. This does NOT produce finiteness of the
cover's sections, nor assert coherence for arbitrary proper schemes. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {X Y : Scheme.{u}} [IsReduced X]

theorem properSurjective_reducedTarget_globalSections_finite_of_source
    (p : X ⟶ Spec (.of R)) (π : Y ⟶ X) [IsProper π] [Surjective π]
    (hfinite : letI := (π ≫ p).sectionsAlgebra ⊤; Module.Finite R Γ(Y,⊤)) :
    letI := p.sectionsAlgebra ⊤; Module.Finite R Γ(X,⊤) := by
  letI := p.sectionsAlgebra ⊤
  letI := (π ≫ p).sectionsAlgebra ⊤
  letI : Module.Finite R Γ(Y,⊤) := hfinite
  letI : IsSchemeTheoreticallyDominant π :=
    IsSchemeTheoreticallyDominant.of_isDominant π
  exact Module.Finite.of_injective
    (affineStructuralSectionMap (π ≫ p) p π rfl).toLinearMap
    (π.app_injective ⊤)

end VasiuICM
#print axioms VasiuICM.properSurjective_reducedTarget_globalSections_finite_of_source
