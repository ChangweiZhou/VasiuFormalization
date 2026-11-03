import RequestProject.Reuse.FiniteFlatAffineSections
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
example
    {D T : Scheme.{u}} (g : D ⟶ T)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    (U : T.affineOpens) :
    letI : Algebra Γ(T,U) Γ(D,g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    Module.Finite Γ(T,U) Γ(D,g ⁻¹ᵁ U) ∧
    Module.FinitePresentation Γ(T,U) Γ(D,g ⁻¹ᵁ U) ∧
    Module.Projective Γ(T,U) Γ(D,g ⁻¹ᵁ U) := finiteFlat_affineSections_finite_projective g U
end VasiuICM
#print axioms VasiuICM.finiteFlat_affineSections_finite_projective
