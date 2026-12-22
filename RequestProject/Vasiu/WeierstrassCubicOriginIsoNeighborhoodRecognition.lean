import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodAdmissibleCoordinates
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodProjectiveAttachment
import RequestProject.Vasiu.WeierstrassCubicTriangularVariableChangeCoefficients

/-! # An original origin-preserving projective isomorphism is admissible

The original isomorphism supplies its actual affine restriction, local
origin neighbourhood, regular-parameter comparison, and pole bounds.
These recover a VariableChange, whose coefficient identity identifies the
source curve. Scheme-theoretic density then identifies the original
projective map with the existing projective variable-change constructor.

The only hypotheses on the given isomorphism are preservation of the
original origin and commutation with the original coefficient-base maps.
Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

theorem exists_variableChange_of_originPreserving_projectiveIso
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (he : e.hom ≫ structureMorphism W' = structureMorphism W) :
    ∃ v : WeierstrassCurve.VariableChange A, ∃ h : v • W' = W,
      e.hom = eqToHom (congrArg projectiveScheme h.symm) ≫ projectiveVariableChange W' v := by
  obtain ⟨v, hx, hy⟩ :=
    affineChartRingHomOfOriginPreservingIso_admissible_coordinates W W' e hO he
  have hcurve : v • W' = W := variableChange_eq_of_actual_affine_coordinates W W' v
    (affineChartRingHomOfOriginPreservingIso W W' e hO)
    (affineChartRingHomOfOriginPreservingIso_base W W' e hO he) hx hy
  refine ⟨v, hcurve, ?_⟩
  subst W
  simpa only [eqToHom_refl, Category.id_comp] using!
    originPreservingIso_eq_projectiveVariableChange_of_coordinates W' v e hO he hx hy

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.exists_variableChange_of_originPreserving_projectiveIso
