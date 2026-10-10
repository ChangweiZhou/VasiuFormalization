import RequestProject.Reuse.AnthropicIdentityDifferentialComparison

/-! # Identity differential frames over a general coefficient base

A smooth relative-dimension-one group has a genuine local frame of its
identity differential sheaf around every base point. The frame is pulled
back from an actual smooth Kähler basis near the original identity. The
base need not be a field, and no frame or global trivialization is input.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GoodReductionJacobian.RelativeGroupLaw
universe u
variable {R : Type u} [CommRing R]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g) [SmoothOfRelativeDimension 1 g]

theorem exists_identityDifferentialLocalFrame
    (s : Spec (CommRingCat.of R)) :
    ∃ U : (Spec (CommRingCat.of R)).Opens, s ∈ U ∧
      ∃ ξ : Γ(LG.identityDifferentials, U), Scheme.Modules.IsFrameOn ξ U := by
  obtain ⟨V, hsV, e, he⟩ :=
    g.exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension 1
      (LG.identitySection.base s)
  have hframe : Scheme.Modules.IsFrameOn (e 0) V :=
    Scheme.Modules.isFrameOn_of_forall_exists_basis_one g.kaehler e he
  refine ⟨LG.identitySection ⁻¹ᵁ V, hsV,
    Scheme.Modules.pullbackLocalSection LG.identitySection (e 0), ?_⟩
  exact hframe.pullbackLocalSection LG.identitySection

end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.exists_identityDifferentialLocalFrame
